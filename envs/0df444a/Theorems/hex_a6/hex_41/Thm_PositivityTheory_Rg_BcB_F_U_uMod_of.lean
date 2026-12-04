-- Prove2me | Theorems.hex_a6.hex_41.Thm_PositivityTheory_Rg_BcB_F_U_uMod_of
-- name    : PositivityTheory.Rg.BcB.F.U.uMod_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:03:59.784598+00:00
-- url     : https://prove2.me/theorems/a64140f3-6a99-5171-a257-58e0f3494289
-- title:
--   U: u Mod of
-- statement:
--   The U construction uses the u Mod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ExistsEigv.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ExistsEigv.lean#L61-L66

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [instance] UFam.ft

theorem PositivityTheory.Rg.BcB.F.U.uMod_of (h1 : SphOne) (h2 : SpecTrace) (hE : GlobalTheory.BCT.Unr E) {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n}
    {K' : ∀ w : Pl E, Subgroup (UL n w)} (F : UFam S lam K') {B : Finset (Pl E)} (hB : LevelOff S B K')
    (g : ∀ w : Pl E, UL n w → ℂ) : Nonempty (UMod F B g) := by sorry
