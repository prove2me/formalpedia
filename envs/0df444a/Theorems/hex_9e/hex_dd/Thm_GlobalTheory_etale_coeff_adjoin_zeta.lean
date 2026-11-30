-- Prove2me | Theorems.hex_9e.hex_dd.Thm_GlobalTheory_etale_coeff_adjoin_zeta
-- name    : GlobalTheory.etale_coeff_adjoin_zeta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:01.463058+00:00
-- url     : https://prove2.me/theorems/9eddd774-199a-5a44-9037-a0358f19d6fd
-- title:
--   Global Theory: etale coeff adjoin zeta
-- statement:
--   The Global Theory construction uses the etale coeff adjoin zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EtaleOfSemilocalDedekindOfBirational.lean#L187-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EtaleOfSemilocalDedekindOfBirational.lean#L187-L273

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Models

theorem GlobalTheory.etale_coeff_adjoin_zeta (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E)
    (l l₁ : Level H) (c : Coeff l) (c₁ : Coeff l₁) (p N : ℕ) (W : ValuationSubring ℂ)
    (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (hNp : N.Coprime p) (hN : 0 < N)
    (hF : c₁.F = c.F ⊔ IntermediateField.adjoin ℚ {zeta N}) (b : c.V W →+* c₁.V W)
    (hb : IsIncl b) : Etale (spMap b) := by sorry
