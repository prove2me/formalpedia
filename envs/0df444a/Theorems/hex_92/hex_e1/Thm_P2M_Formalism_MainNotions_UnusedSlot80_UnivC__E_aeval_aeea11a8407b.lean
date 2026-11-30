-- Prove2me | Theorems.hex_92.hex_e1.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__E_aeval_aeea11a8407b
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivC__E_aeval_aeea11a8407b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:30:38.690358+00:00
-- url     : https://prove2.me/theorems/92e111f7-23c9-5b65-b975-7a218e5cf3b0
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ C  E aeval aeea11a8407b: P2 M Formalism Main Notions Unused Slot80 Univ C  E aeval aeea11a8407b
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ C  E aeval aeea11a8407b construction uses the P2 M Formalism Main Notions Unused Slot80 Univ C  E aeval aeea11a8407b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L517-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L517-L537

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
variable (T : LocLat G Qp LL O) (A : ArcP n) (a : ZMod n) (e : ℕ) {d : ℕ} (b : Fin d → W.DD T)

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivC__E_aeval_aeea11a8407b (P : Polynomial O) : ∀ x : W.EE,
    W.γE W.gam (Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE) P x) =
      Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE) P (W.γE W.gam x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivC».«γE_aeval» := P2M_Formalism_MainNotions_UnusedSlot80_UnivC__E_aeval_aeea11a8407b
