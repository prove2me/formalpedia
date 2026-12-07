-- Prove2me | Theorems.hex_98.hex_95.Thm_P2M_PositivityTheory_Rg_Sw_Glob_GenInfH_cT_neg__914681f932cf
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_GenInfH_cT_neg__914681f932cf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:24:38.597899+00:00
-- url     : https://prove2.me/theorems/9895eec4-c868-51c4-b971-1284af8e099b
-- title:
--   P2 M Positivity Theory Rg Sw Glob Gen Inf H c T neg  914681f932cf: P2 M Positivity Theory Rg Sw Glob Gen Inf H c T neg  914681f932cf
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Gen Inf H c T neg  914681f932cf construction uses the P2 M Positivity Theory Rg Sw Glob Gen Inf H c T neg  914681f932cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenInf.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenInf.lean#L39-L41

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Definitions.hex_eb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenInf
import Theorems.hex_4e.hex_55.Thm_GlobalTheory_Member_Arch_mat_ext
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenInfH
open PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.PlaceFactsH
open Formalism.IndefR.Eqv (psiT glueA splitInv psiT_glueA finPart_glueA ae_ext' mat_ext)
variable {D : D7} {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_Glob_GenInfH_cT_neg__914681f932cf {R : Type} [CommRing R] (σ : R →+* R) (M : Matrix (Fin n) (Fin n) R) :
    Formalism.UG.cT σ (-M) = -Formalism.UG.cT σ M := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«GenInfH».«cT_neg'» := P2M_PositivityTheory_Rg_Sw_Glob_GenInfH_cT_neg__914681f932cf
