-- Prove2me | Theorems.hex_a5.hex_c2.Thm_GlobalTheory_CompanionTheory_GE_Step_twist_smulHom_app
-- name    : GlobalTheory.CompanionTheory.GE.Step.twist_smulHom_app
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:56:08.939061+00:00
-- url     : https://prove2.me/theorems/a5c2c8c4-ae3a-5bc7-b80a-436904b67cb2
-- title:
--   Step: twist smul Hom app
-- statement:
--   The Step construction uses the twist smul Hom app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistSmulHomApp.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistSmulHomApp.lean#L94-L100

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
variable {X : Scheme.{0}} {P : X.Modules}

theorem GlobalTheory.CompanionTheory.GE.Step.twist_smulHom_app (L : ReciprocityTheory.ChartRestriction.G.Semi.LB X) (F : X.Modules) (r : Γ(X, ⊤))
    (V : X.Opens) (s : Γ(GlobalTheory.twist F L, V)) :
    (GlobalTheory.Twist.map L (GroundTheory.Arith.SchemeCoh.smulHom F r)).app V s = restrictTop V r • s := by sorry
