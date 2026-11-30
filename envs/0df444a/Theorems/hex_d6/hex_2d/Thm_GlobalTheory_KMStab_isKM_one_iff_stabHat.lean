-- Prove2me | Theorems.hex_d6.hex_2d.Thm_GlobalTheory_KMStab_isKM_one_iff_stabHat
-- name    : GlobalTheory.KMStab.isKM_one_iff_stabHat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:15:03.333631+00:00
-- url     : https://prove2.me/theorems/d62d0c3a-9f8a-5384-b225-9f9fabd2a02b
-- title:
--   KMStab: is KM one iff stab Hat
-- statement:
--   The KMStab construction uses the is KM one iff stab Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLatticeIffHat.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLatticeIffHat.lean#L22-L48

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.KMStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.KMStab.isKM_one_iff_stabHat (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E))
    (k : Matrix (Fin n) (Fin n) (RA F E)) (hk : IsUA c G k) :
    IsKM c G L 1 k ↔ GlobalTheory.Mem.Vol.StabHat F L k := by sorry
