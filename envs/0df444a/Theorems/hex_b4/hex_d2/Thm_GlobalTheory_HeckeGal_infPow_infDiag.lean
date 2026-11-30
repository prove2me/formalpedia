-- Prove2me | Theorems.hex_b4.hex_d2.Thm_GlobalTheory_HeckeGal_infPow_infDiag
-- name    : GlobalTheory.HeckeGal.infPow_infDiag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:40:10.429141+00:00
-- url     : https://prove2.me/theorems/b4d22c3d-6587-5cc7-aee1-b03df9c367be
-- title:
--   Hecke Gal: inf Pow inf Diag
-- statement:
--   The Hecke Gal construction uses the inf Pow inf Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InfPowConjDiagUnits.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InfPowConjDiagUnits.lean#L11-L16

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_fa.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InfPowConjDiagUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.HeckeGal

theorem GlobalTheory.HeckeGal.infPow_infDiag {E : Type} [Field E] [NumberField E] (n : (E →+* ℂ) → ℤ) (k : Eˣ) :
    infPow n (infDiag k) = infPow n (diagUnits E k) := by sorry
