-- Prove2me | Theorems.hex_ab.hex_23.Thm_PI_OrbJet_AU_Gxz_supported
-- name    : PI.OrbJet.AU.Gxz_supported
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:48:16.152364+00:00
-- url     : https://prove2.me/theorems/ab233135-3255-5481-b7b2-c3c2da9cc1e9
-- title:
--   AU: Gxz supported
-- statement:
--   The AU construction uses the Gxz supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/UnivEqBiUnion.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetDegreeBound/UnivEqBiUnion.lean#L115-L123

import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Definitions.hex_6a.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_UnivEqBiUnion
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
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet PI.OrbJet.OrbW PI.OrbShared PI.OrbJet.OJ
variable (D : D7) (p : ℕ) [Fact p.Prime]

theorem PI.OrbJet.AU.Gxz_supported {N0 N1 : ℕ} (r : Pl D) (nu : ZMod (nP D p) → YoungDiagram) (I : ColChoice N1 nu) :
    MvPolynomial.rename (xzMap (N0 := N0) (N1 := N1) (orbE D p r)) (Gxz N0 N1 nu I) ∈
      MvPolynomial.supported ℤ (xzLetter ⁻¹' Set.range (orbMap D p r)) := by sorry
