-- Prove2me | Theorems.hex_cd.hex_d3.Thm_GlobalTheory_LiftCong_move_mem_of_entries
-- name    : GlobalTheory.LiftCong.move_mem_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:48:41.593117+00:00
-- url     : https://prove2.me/theorems/cdd39afe-6c86-5957-b54b-b30a14b0f8e8
-- title:
--   Lift Cong: move mem of entries
-- statement:
--   The Lift Cong construction uses the move mem of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelLiftFiniteCongruence.lean#L13-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelLiftFiniteCongruence.lean#L13-L52

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_71.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruence
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftCong

theorem GlobalTheory.LiftCong.move_mem_of_entries {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (s : A →+* B)
    (hs : Function.Bijective s) (S : Subring B) (β : GL (Fin n) B) (L : AddSubgroup (Fin n → A))
    (hL : ∀ z, z ∈ L ↔ ∀ i, (Units.val (β⁻¹ : GL (Fin n) B)).mulVec (fun a => s (z a)) i ∈ S)
    (k : Matrix (Fin n) (Fin n) A) (y : Matrix (Fin n) (Fin n) S)
    (hk : k.map s = β.val * y.map S.subtype * (β⁻¹ : GL (Fin n) B).val) (c : A) (N : ℕ)
    (hy : ∀ i j, ∃ t ∈ S, s c * (((y - 1 : Matrix (Fin n) (Fin n) S) i j : S) : B) = N * t) :
    ∀ z ∈ L, ∃ w ∈ L, k.mulVec (fun i => c * z i) - (fun i => c * z i) = N • w := by sorry
