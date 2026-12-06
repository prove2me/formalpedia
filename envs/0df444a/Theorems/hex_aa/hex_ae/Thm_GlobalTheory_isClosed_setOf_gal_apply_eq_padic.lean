-- Prove2me | Theorems.hex_aa.hex_ae.Thm_GlobalTheory_isClosed_setOf_gal_apply_eq_padic
-- name    : GlobalTheory.isClosed_setOf_gal_apply_eq_padic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:46.381503+00:00
-- url     : https://prove2.me/theorems/aaae9eb7-985d-5e1e-822e-74fea58d6b17
-- title:
--   Global Theory: is Closed set Of gal apply eq padic
-- statement:
--   The Global Theory construction uses the is Closed set Of gal apply eq padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTransitiveOnPrimePowerRootSystems.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTransitiveOnPrimePowerRootSystems.lean#L11-L27

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_3f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTransitiveOnRootsOfPrimeStatement
import Definitions.hex_26.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTransitiveOnPrimePowerRootSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory

theorem GlobalTheory.isClosed_setOf_gal_apply_eq_padic (l : ℕ) [Fact l.Prime] (a b : Om l) :
    IsClosed {g : GQ l | g a = b} := by sorry
