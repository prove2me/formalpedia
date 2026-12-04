-- Prove2me | Theorems.hex_8e.hex_6c.Thm_Formalism_L2_SG_Pf_WFL_hJ_crdA
-- name    : Formalism.L2.SG.Pf.WFL.hJ_crdA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:59.048264+00:00
-- url     : https://prove2.me/theorems/8e6c1435-e5c3-53fd-b2f1-2125b82c948e
-- title:
--   WFL: h J crd A
-- statement:
--   The WFL construction uses the h J crd A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean#L33-L36

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.WFL.hJ_crdA (A : UnitaryGroupInstance D) (v : InfinitePlace A.I.F) (p q : (VS D).V) :
    hJ (A.I.ε v) (rv A.I v (crdOf A.I A.ιE A.bas p)) (rv A.I v (crdOf A.I A.ιE A.bas q)) =
      A.I.φ v (A.ιE.symm ((VS D).hT p q)) := by sorry
