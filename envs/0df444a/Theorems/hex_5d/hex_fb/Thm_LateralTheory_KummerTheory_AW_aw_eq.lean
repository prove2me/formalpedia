-- Prove2me | Theorems.hex_5d.hex_fb.Thm_LateralTheory_KummerTheory_AW_aw_eq
-- name    : LateralTheory.KummerTheory.AW.aw_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:57.540336+00:00
-- url     : https://prove2.me/theorems/5dfb3d88-b82d-5cd6-a312-541a0fa3d2ed
-- title:
--   AW: aw eq
-- statement:
--   The AW construction uses the aw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCut.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCut.lean#L72-L76

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_c4.hex_ac.Def_Development_EtaleCohomology_TateTwists_CupflipWdPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_8f.hex_c8.Def_Development_EtaleCohomology_KummerTheory_CupAWCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R] {E : Spc} {I J K : Cx R} {n m k : ℤ} {U : Scheme.{0}}
variable (μ : Pair I J K) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m)
variable {μ α β}

theorem LateralTheory.KummerTheory.AW.aw_eq {hk : n + m = k} {γ : Cochain ((chains R).obj E) K k} (hγ : μ.IsAW hk α β γ) (N : ℕ) (w : ℤ)
    (h : -(N : ℤ) + k = w) (x : Sx E N U) : ev γ N w h U x = ∑ p : Fin (N + 1), (((m * (p : ℕ)).negOnePow : ℤˣ) : ℤ) •
      pr μ α β w U p (N - p) (x.sub 0 p (by omega)) (x.sub p (N - p) (by omega)) := by sorry
