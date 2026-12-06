-- Prove2me | Theorems.hex_a3.hex_3a.Thm_PositivityTheory_Rg_BcB_F_RS_ReadingModuleProducts_prodT_tmul
-- name    : PositivityTheory.Rg.BcB.F.RS.ReadingModuleProducts.prodT_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:48.243147+00:00
-- url     : https://prove2.me/theorems/a33adb3b-24db-5db0-bbbb-dce08d57b538
-- title:
--   Reading Module Products: prod T tmul
-- statement:
--   The Reading Module Products construction uses the prod T tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PReadModOf.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PReadModOf.lean#L26-L27

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f4.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PReadModOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.F.RS.ReadingModuleProducts
variable {G1 G2 Y1 Y2 : Type} [Group G1] [Group G2]
  {P1 : Submodule ℂ (Y1 → ℂ)} {P2 : Submodule ℂ (Y2 → ℂ)}

theorem PositivityTheory.Rg.BcB.F.RS.ReadingModuleProducts.prodT_tmul (A : Submodule ℂ P1) (B : Submodule ℂ P2) (u : A) (v : B) :
    prodT A B (u ⊗ₜ v) = fun x => u.1.1 x.1 * v.1.1 x.2 := by sorry

attribute [defeq] PositivityTheory.Rg.BcB.F.RS.ReadingModuleProducts.prodT_tmul
