-- Prove2me | Theorems.hex_88.hex_7a.Thm_P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__93e770cb0c3f
-- name    : P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__93e770cb0c3f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:40.714317+00:00
-- url     : https://prove2.me/theorems/887a0dbd-2b57-5320-8008-db959446f877
-- title:
--   P2 M Positivity Theory Rg Bc B E E3 asm fd range  93e770cb0c3f: P2 M Positivity Theory Rg Bc B E E3 asm fd range  93e770cb0c3f
-- statement:
--   The P2 M Positivity Theory Rg Bc B E E3 asm fd range  93e770cb0c3f construction uses the P2 M Positivity Theory Rg Bc B E E3 asm fd range  93e770cb0c3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L74-L83

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__93e770cb0c3f {ι : Type} (f : ι → H E a b → ℂ) (i : ι) (h₂ : ∀ i m₁, ∃ φ : Sm E b, φ.1 = fun x => f i (m₁, x))
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (slices₂ f))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x y => f i (x, y))) := by sorry

alias «PositivityTheory».«Rg».«BcB».«E».«E3».«asm».«fd_range₂» := P2M_PositivityTheory_Rg_BcB_E_E3_asm_fd_range__93e770cb0c3f
