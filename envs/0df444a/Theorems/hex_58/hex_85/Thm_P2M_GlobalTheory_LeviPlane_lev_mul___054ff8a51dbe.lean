-- Prove2me | Theorems.hex_58.hex_85.Thm_P2M_GlobalTheory_LeviPlane_lev_mul___054ff8a51dbe
-- name    : P2M_GlobalTheory_LeviPlane_lev_mul___054ff8a51dbe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:41:58.179783+00:00
-- url     : https://prove2.me/theorems/5885e01e-fc48-5ba7-9dc3-6a5e92d0e9b0
-- title:
--   P2 M Global Theory Levi Plane lev mul   054ff8a51dbe: P2 M Global Theory Levi Plane lev mul   054ff8a51dbe
-- statement:
--   The P2 M Global Theory Levi Plane lev mul   054ff8a51dbe construction uses the P2 M Global Theory Levi Plane lev mul   054ff8a51dbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementAdapted.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementAdapted.lean#L125-L133

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviPlane
variable {R : Type} [CommRing R] {c : R →+* R} {n : ℕ}

theorem P2M_GlobalTheory_LeviPlane_lev_mul___054ff8a51dbe {J : Matrix (Fin n) (Fin n) R} {X Y : Fin n → R} {k : ℕ} (ι : Matrix (Fin n) (Fin k) R)
    (hι : ∀ j, fm c J (fun i => ι i j) X = 0 ∧ fm c J (fun i => ι i j) Y = 0) (s r : R) :
    lev c J X Y s r * ι = ι := by sorry

alias «GlobalTheory».«LeviPlane».«lev_mul_ι» := P2M_GlobalTheory_LeviPlane_lev_mul___054ff8a51dbe
