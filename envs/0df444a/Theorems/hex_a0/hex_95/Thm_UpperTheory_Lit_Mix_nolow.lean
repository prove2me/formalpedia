-- Prove2me | Theorems.hex_a0.hex_95.Thm_UpperTheory_Lit_Mix_nolow
-- name    : UpperTheory.Lit.Mix.nolow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:14:10.858477+00:00
-- url     : https://prove2.me/theorems/a0957f65-e353-5d98-a5b9-396923f589bb
-- title:
--   Mix: nolow
-- statement:
--   The Mix construction uses the nolow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MNolow.lean#L72-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MNolow.lean#L72-L230

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_9d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyDisjointProductIrreducibleOfPolynomialRin
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_db.hex_f9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MFront
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MBound
import Definitions.hex_dc.hex_60.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_Imports
import Definitions.hex_27.hex_1f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TScalarFull
import Definitions.hex_fe.hex_52.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MNolow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas

theorem UpperTheory.Lit.Mix.nolow :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin r) k) V) (A : Multiset (IrrGL k)) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ), r < t → HasSupport σ A → IsUnitarisable σ → IsUnitaryChar χ → (IrrGL.ofChar χ hχ).nu (-((t : ℂ) - 1) / 2) ∉ A := by sorry
