-- Prove2me | Theorems.hex_67.hex_05.Thm_GlobalTheory_SiegelConv_smul_incM_lagP
-- name    : GlobalTheory.SiegelConv.smul_incM_lagP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:59:18.861934+00:00
-- url     : https://prove2.me/theorems/67052a2a-ee22-5e1e-b834-ad72453361d9
-- title:
--   Siegel Conv: smul inc M lag P
-- statement:
--   The Siegel Conv construction uses the smul inc M lag P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulIncMLagP.lean#L65-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulIncMLagP.lean#L65-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SiegelConv

theorem GlobalTheory.SiegelConv.smul_incM_lagP {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n d d₁ : ℕ}
    (ι : Matrix (Fin d) (Fin d₁) E) (x : Fin d → E) (t : AF F) (p : Matrix (Fin d₁) (Fin n) E × (Fin n ⊕ Fin n → E)) :
    t • incM F (lagP n ι x p) = incM F ι * ((t • incM F p.1) * (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E))ᵀ) +
      Matrix.vecMulVec (incV F x) (fun i => t • inclR (F := F) (AF F) (p.2 i)) := by sorry
