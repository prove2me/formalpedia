-- Prove2me | Theorems.hex_d5.hex_7c.Thm_GlobalTheory_TraceSmall_exists_bound
-- name    : GlobalTheory.TraceSmall.exists_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:07:53.290266+00:00
-- url     : https://prove2.me/theorems/d57c1fe2-ae3b-509c-a836-ef798c10e5eb
-- title:
--   Trace Small: exists bound
-- statement:
--   The Trace Small construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceIntegralOfSmallAtOtherPlaces.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceIntegralOfSmallAtOtherPlaces.lean#L27-L45

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescent
import Definitions.hex_2b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceIntegralOfSmallAtOtherPlaces
import Theorems.hex_6d.hex_ca.Thm_GlobalTheory_CM_NumInh_exists_bound
import Theorems.hex_2c.hex_80.Thm_GlobalTheory_SupFinite_exists_bound
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_UnitTheta_exists_bound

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
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped WithZero
open GlobalTheory GlobalTheory.TraceSmall

theorem GlobalTheory.TraceSmall.exists_bound {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : HeightOneSpectrum (𝓞 K)) {m : ℕ} (y : Fin m → L) :
    ∃ N : ℕ, ∀ la' : HeightOneSpectrum (𝓞 L), la'.asIdeal.under (𝓞 K) = p.asIdeal → ∀ k,
      la'.valuation L (y k) ≤ WithZero.exp (N : ℤ) := by sorry
