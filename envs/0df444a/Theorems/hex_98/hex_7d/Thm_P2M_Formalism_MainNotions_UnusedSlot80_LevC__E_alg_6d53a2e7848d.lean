-- Prove2me | Theorems.hex_98.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC__E_alg_6d53a2e7848d
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevC__E_alg_6d53a2e7848d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:12:00.23583+00:00
-- url     : https://prove2.me/theorems/987dc63e-34bb-5808-96e1-4b27da0ab6fa
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev C  E alg 6d53a2e7848d: P2 M Formalism Main Notions Unused Slot80 Lev C  E alg 6d53a2e7848d
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev C  E alg 6d53a2e7848d construction uses the P2 M Formalism Main Notions Unused Slot80 Lev C  E alg 6d53a2e7848d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InNOfPiLam.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InNOfPiLam.lean#L41-L42

import Definitions.hex_d3.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecOfP
import Definitions.hex_c7.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_InNOfPiLam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O]

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevC__E_alg_6d53a2e7848d (a : LetA O n) : W.φE (algebraMap (LetA O n) W.EE a) = algebraMap (LetA O n) W.EE (W.φA a) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevC».«φE_alg» := P2M_Formalism_MainNotions_UnusedSlot80_LevC__E_alg_6d53a2e7848d
