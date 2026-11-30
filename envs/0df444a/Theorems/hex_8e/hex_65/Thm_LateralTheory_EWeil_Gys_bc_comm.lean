-- Prove2me | Theorems.hex_8e.hex_65.Thm_LateralTheory_EWeil_Gys_bc_comm
-- name    : LateralTheory.EWeil.Gys.bc_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:24:08.247328+00:00
-- url     : https://prove2.me/theorems/8e655b73-0a92-524f-9630-57a0f344eb9b
-- title:
--   Gys: bc comm
-- statement:
--   The Gys construction uses the bc comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/GysinSeqCut.lean#L194-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/GysinSeqCut.lean#L194-L202

import Definitions.hex_f1.hex_da.Def_Development_EtaleCohomology_WeilConjectures_FermatCount
import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys

theorem LateralTheory.EWeil.Gys.bc_comm {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P P' : Type 1} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [AddCommGroup P'] [Module R M] [Module R N] [Module R P] [Module R P'] (f : M →ₗ[R] P) (g : P →ₗ[R] N)
    (f' : M →ₗ[R] P') (g' : P' →ₗ[R] N) (m r : ℕ) (h : ∀ x, g (f x) = m ^ r • g' (f' x)) (x : TensorProduct R A M) :
    g.baseChange A (f.baseChange A x) = (m : A) ^ r • g'.baseChange A (f'.baseChange A x) := by sorry
