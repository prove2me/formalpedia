-- Prove2me | Theorems.hex_c3.hex_c9.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___let__3199d23f0394
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf___let__3199d23f0394
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:59:39.80215+00:00
-- url     : https://prove2.me/theorems/c3c925d9-840f-51c3-8dd6-0ab8f49a772b
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf   let  3199d23f0394: P2 M Formalism Main Notions N Ln34 framepf   let  3199d23f0394
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf   let  3199d23f0394 construction uses the P2 M Formalism Main Notions N Ln34 framepf   let  3199d23f0394 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfDict.lean#L128-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfDict.lean#L128-L164

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {O : Type} [CommRing O] {n : ℕ}
variable (π' : LetA O n) (i : ZMod n) (hπ0 : PowerSeries.constantCoeff (π' i) = 0)
include hπ0

theorem P2M_Formalism_MainNotions_N_Ln34_framepf___let__3199d23f0394 (γ₀ : PowerSeries O →ₐ[O] PowerSeries O)
    (hγ0 : PowerSeries.constantCoeff (γ₀ PowerSeries.X) = 0) (G : PowerSeries O)
    (hG0 : PowerSeries.constantCoeff G = 0) (hG : γ₀ (π' i) = PowerSeries.subst (π' i) G)
    (g : PowerSeries O) :
    letγ γ₀ (framepf_ι π' i g) = framepf_ι π' i (PowerSeries.subst G g) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_ι_letγ» := P2M_Formalism_MainNotions_N_Ln34_framepf___let__3199d23f0394
