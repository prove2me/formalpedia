-- Prove2me | Theorems.hex_6e.hex_4e.Thm_UpperTheory_center_envelopingGL_le_adjoin_quantumDet
-- name    : UpperTheory.center_envelopingGL_le_adjoin_quantumDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:02.54516+00:00
-- url     : https://prove2.me/theorems/6e4ed0f6-b38b-5dc7-8488-712584b6e76e
-- title:
--   Upper Theory: center enveloping GL le adjoin quantum Det
-- statement:
--   The Upper Theory construction uses the center enveloping GL le adjoin quantum Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CenterEnvelopingGLLeAdjoinQuantumDet.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CenterEnvelopingGLLeAdjoinQuantumDet.lean#L29-L49

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HarishChandraProjQuantumDetEqProd
import Definitions.hex_9c.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricSubalgebraLeAdjoinRangeProdCAddXComplex
import Definitions.hex_cf.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterEnvelopingGLLeAdjoinQuantumDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.center_envelopingGL_le_adjoin_quantumDet :
    ∀ n : ℕ, Subalgebra.center ℂ (GroundTheory.Automorphic.HarishChandra.U n) ≤ Algebra.adjoin ℂ (Set.range fun u : ℂ => Formalism.REAL.qdet (fun i j : Fin n => GroundTheory.Automorphic.HarishChandra.e (i, j)) u) := by sorry
