-- Prove2me | Theorems.hex_7a.hex_4b.Thm_GlobalTheory_BdRLatticeGens_iota_sigma
-- name    : GlobalTheory.BdRLatticeGens.iota_sigma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:55:59.133482+00:00
-- url     : https://prove2.me/theorems/7a4bded1-ee66-5bef-8382-c4a6ed3e263f
-- title:
--   Bd RLattice Gens: iota sigma
-- statement:
--   The Bd RLattice Gens construction uses the iota sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBdRPlusLatticeGeneratorsDdR.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBdRPlusLatticeGeneratorsDdR.lean#L12-L18

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRFiltrationKerThetaGeneratorFactsStatement
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusLatticeGeneratorsDdR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BdRLatticeGens
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BdRLatticeGens.iota_sigma {K : FinExt l} {P : LocPrime l} {AI : LocAinf l P} {T : LocTied l P AI} {C : Core l}
    (hF : Fits T C) (g : ↥(GK K)) (b : Per.Bcris l) :
    C.ι (Per.σB (g : GQ l) b) = Per.σD (g : GQ l) (C.ι b) := by sorry
