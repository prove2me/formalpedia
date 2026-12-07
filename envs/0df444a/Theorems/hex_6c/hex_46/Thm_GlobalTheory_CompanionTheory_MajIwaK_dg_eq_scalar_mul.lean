-- Prove2me | Theorems.hex_6c.hex_46.Thm_GlobalTheory_CompanionTheory_MajIwaK_dg_eq_scalar_mul
-- name    : GlobalTheory.CompanionTheory.MajIwaK.dg_eq_scalar_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:59.385902+00:00
-- url     : https://prove2.me/theorems/6c465827-254b-556c-902f-c062dba7c92f
-- title:
--   Maj Iwa K: dg eq scalar mul
-- statement:
--   The Maj Iwa K construction uses the dg eq scalar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWBorelMul.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormWBorelMul.lean#L30-L41

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWBorelMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajIwaK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.MajIwaK.dg_eq_scalar_mul (t1 t2 t3 : (𝔸[K])ˣ) :
    (dg t1 t2 t3 : Ad3.K.G3K K) = dg t3 t3 t3 * dg (t1 * t2⁻¹ * (t2 * t3⁻¹)) (t2 * t3⁻¹) 1 := by sorry
