-- Prove2me | Theorems.hex_ae.hex_41.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_lim_endo
-- name    : Formalism.L2.FormalSeriesBounds.StartSelf.lim_endo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:58:29.956455+00:00
-- url     : https://prove2.me/theorems/ae4140b7-7873-424b-ab83-50f49428876f
-- title:
--   Start Self: lim endo
-- statement:
--   The Start Self construction uses the lim endo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePStartSelf.lean#L86-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePStartSelf.lean#L86-L109

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Theorems.hex_e0.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_comp1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
open Formalism.L2.FormalSeriesBounds.StartSelf
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd d : ℕ}

theorem Formalism.L2.FormalSeriesBounds.StartSelf.lim_endo (Y : FBChart C V O dd) (em : ZMod d → (O →+* C)) (hemI : ∀ a x, V.Ge 0 (em a x)) (sh : ZMod d)
    (hconj : ∀ a x, em a (star x) = em (a + sh) x) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hεx : ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y)
    (M : ℕ → O) (hM : ∀ (N : ℕ) a, V.Ge ((N + 1 : ℕ) : ℝ) (em a (M (N + 1) - M N))) :
    ∃ φ : Pt C 1 dd, (∀ i, IntS V (φ i)) ∧ (∀ i, MvPowerSeries.constantCoeff (φ i) = 0) ∧
      comp1 φ (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
        addOf Y.B.G.F (comp1 φ (pt C (n := 2) dd 0)) (comp1 φ (pt C (n := 2) dd 1)) ∧
      ∀ i, TendsS V (fun n => Y.B.A.act (M n * ε ^ V.l ^ n) i) (φ i) := by sorry
