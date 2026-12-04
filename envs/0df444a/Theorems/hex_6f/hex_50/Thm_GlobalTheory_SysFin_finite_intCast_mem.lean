-- Prove2me | Theorems.hex_6f.hex_50.Thm_GlobalTheory_SysFin_finite_intCast_mem
-- name    : GlobalTheory.SysFin.finite_intCast_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:17:44.920482+00:00
-- url     : https://prove2.me/theorems/6f504cef-203b-5c67-ad04-40d8d1b701a2
-- title:
--   Sys Fin: finite int Cast mem
-- statement:
--   The Sys Fin construction uses the finite int Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyLocalGlobal.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisFamilyLocalGlobal.lean#L31-L39

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenvalueSystemSetFiniteStatement
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisationPointEigenSystemMemStatement
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFactsStatement
import Definitions.hex_ce.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyLocalGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.SysFin
open GlobalTheory.CoefDuty

theorem GlobalTheory.SysFin.finite_intCast_mem {K : Type} [Field K] [NumberField K] (N : ℤ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by sorry
