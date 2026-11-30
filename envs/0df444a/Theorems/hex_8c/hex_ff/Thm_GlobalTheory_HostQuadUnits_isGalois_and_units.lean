-- Prove2me | Theorems.hex_8c.hex_ff.Thm_GlobalTheory_HostQuadUnits_isGalois_and_units
-- name    : GlobalTheory.HostQuadUnits.isGalois_and_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:03:50.493266+00:00
-- url     : https://prove2.me/theorems/8cff0d52-1291-54d1-9112-37b4f43c38ae
-- title:
--   Host Quad Units: is Galois and units
-- statement:
--   The Host Quad Units construction uses the is Galois and units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HostImagQuadraticIsGaloisUnitsPmOne.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HostImagQuadraticIsGaloisUnitsPmOne.lean#L13-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Definitions.hex_c3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsBasisEmbedding
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.HostQuadUnits

theorem GlobalTheory.HostQuadUnits.isGalois_and_units (D : Formalism.BasicNotions.D7) :
    IsGalois ℚ D.host.K ∧ ∀ u : (𝓞 D.host.K)ˣ, u = 1 ∨ u = -1 := by sorry
