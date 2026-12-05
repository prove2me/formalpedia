-- Prove2me | Theorems.hex_bc.hex_08.Thm_UpperTheory_Lit_Bur_BesselFrame_entry_eq
-- name    : UpperTheory.Lit.Bur.BesselFrame.entry_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:44:07.720004+00:00
-- url     : https://prove2.me/theorems/bc089420-ba53-58b8-98db-e3d365eb7f7a
-- title:
--   Bessel Frame: entry eq
-- statement:
--   The Bessel Frame construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L140-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HyperbolicFrameCongruentSplitHermGram.lean#L140-L146

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_PointAtPlaceHom_entry_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
variable {n : Type} [Fintype n]

theorem UpperTheory.Lit.Bur.BesselFrame.entry_eq {p q : Type} [Fintype p] [Fintype q] (J : Matrix n n ℂ) (A : Matrix n p ℂ)
    (B : Matrix n q ℂ) (a : p) (b : q) :
    (Aᴴ * J * B) a b = bf J (fun i => A i a) (fun i => B i b) := by sorry
