-- Prove2me | Theorems.hex_81.hex_5c.Thm_PositivityTheory_RgUd_Form_U_Asm_twKer_mono
-- name    : PositivityTheory.RgUd.Form.U.Asm.twKer_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:19.041564+00:00
-- url     : https://prove2.me/theorems/815cf3d2-c137-5d14-8bf6-3879d2dbfa97
-- title:
--   Asm: tw Ker mono
-- statement:
--   The Asm construction uses the tw Ker mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/UnipBLeColFixOne.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/UnipBLeColFixOne.lean#L17-L21

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_48.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_UnipBLeColFixOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.RgUd.Form.U.Asm.twKer_mono (ρ : Representation ℂ G V) {N₁ N₂ : Subgroup G} (θ₁ : N₁ →* ℂˣ) (θ₂ : N₂ →* ℂˣ) (hN : N₁ ≤ N₂)
    (hθ : ∀ u : N₁, θ₂ ⟨u, hN u.2⟩ = θ₁ u) : twKer ρ N₁ θ₁ ≤ twKer ρ N₂ θ₂ := by sorry
