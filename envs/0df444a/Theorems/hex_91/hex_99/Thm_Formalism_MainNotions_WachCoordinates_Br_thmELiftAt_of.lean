-- Prove2me | Theorems.hex_91.hex_99.Thm_Formalism_MainNotions_WachCoordinates_Br_thmELiftAt_of
-- name    : Formalism.MainNotions.WachCoordinates.Br.thmELiftAt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:09:32.827576+00:00
-- url     : https://prove2.me/theorems/9199e32f-a7b3-52b0-b8f8-c1e6d159302d
-- title:
--   Br: thm ELift At of
-- statement:
--   The Br construction uses the thm ELift At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThmELiftAtOf.lean#L100-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThmELiftAtOf.lean#L100-L120

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Definitions.hex_17.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] (W : LocWach PD LL O v n)
attribute [instance] BrData.ksRing BrData.ksAlg
variable {W}
variable (W) [Fintype (K →ₐ[Qp] LL)]
variable {W}

theorem Formalism.MainNotions.WachCoordinates.Br.thmELiftAt_of (H : BrHyp W) : ThmELiftAt PD (O := O) n W.emb v := by sorry
