-- Prove2me | Theorems.hex_7a.hex_bc.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__A_comm__faf5ded78ce4
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2__A_comm__faf5ded78ce4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:59.226411+00:00
-- url     : https://prove2.me/theorems/7abc06f0-d007-5358-a4dc-55a6a2062d58
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2  A comm  faf5ded78ce4: P2 M Formalism Main Notions Unused Slot80 Relay2  A comm  faf5ded78ce4
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2  A comm  faf5ded78ce4 construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2  A comm  faf5ded78ce4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L38-L39

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2__A_comm__faf5ded78ce4 (g h : W.Gam) (a : LetA O n) : W.γA g (W.γA h a) = W.γA h (W.γA g a) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«γA_comm'» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2__A_comm__faf5ded78ce4
