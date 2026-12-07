-- Prove2me | Theorems.hex_4b.hex_e7.Thm_P2M_GlobalTheory_ConeSmallMid_ne_of_re_ne__bf667b7fe43a
-- name    : P2M_GlobalTheory_ConeSmallMid_ne_of_re_ne__bf667b7fe43a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:02.674773+00:00
-- url     : https://prove2.me/theorems/4be72c7a-a980-54e1-8685-e91e8d626b91
-- title:
--   P2 M Global Theory Cone Small Mid ne of re ne  bf667b7fe43a: P2 M Global Theory Cone Small Mid ne of re ne  bf667b7fe43a
-- statement:
--   The P2 M Global Theory Cone Small Mid ne of re ne  bf667b7fe43a construction uses the P2 M Global Theory Cone Small Mid ne of re ne  bf667b7fe43a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NeOfReNe.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NeOfReNe.lean#L54-L62

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmallMid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ConeSmallMid_ne_of_re_ne__bf667b7fe43a {u v : Circle} {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {w w' : ℂ} (h : w.re ≠ w'.re) :
    (u : ℂ) * (r : ℂ) ^ w ≠ (v : ℂ) * (r : ℂ) ^ w' := by sorry

alias «GlobalTheory».«ConeSmallMid».«ne_of_re_ne'» := P2M_GlobalTheory_ConeSmallMid_ne_of_re_ne__bf667b7fe43a
