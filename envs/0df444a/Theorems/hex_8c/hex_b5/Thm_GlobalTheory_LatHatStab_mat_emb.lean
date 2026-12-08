-- Prove2me | Theorems.hex_8c.hex_b5.Thm_GlobalTheory_LatHatStab_mat_emb
-- name    : GlobalTheory.LatHatStab.mat_emb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:22:44.193924+00:00
-- url     : https://prove2.me/theorems/8cb51002-30b9-5eae-a76c-02c8f1429ee0
-- title:
--   Lat Hat Stab: mat emb
-- statement:
--   The Lat Hat Stab construction uses the mat emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerPreservesAdelicLattice.lean#L52-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerPreservesAdelicLattice.lean#L52-L70

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerPreservesAdelicLattice
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LatHatStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LatHatStab.mat_emb (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : Pl F) (k : GLoc σ J v) (r s : Fin n) :
    (HA.mat (AF F) σ J (emb σ J v k)).1 r s =
      (1 - putAt v 1) * (1 : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) r s + putAt v ((HA.mat (Fv F v) σ J k).1 r s) := by sorry
