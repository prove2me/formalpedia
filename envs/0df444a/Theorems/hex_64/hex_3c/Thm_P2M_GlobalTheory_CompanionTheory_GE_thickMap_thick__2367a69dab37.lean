-- Prove2me | Theorems.hex_64.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_GE_thickMap_thick__2367a69dab37
-- name    : P2M_GlobalTheory_CompanionTheory_GE_thickMap_thick__2367a69dab37
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:55:25.988756+00:00
-- url     : https://prove2.me/theorems/643c3f42-20a8-5557-8419-dd83a0ba9ba0
-- title:
--   P2 M Global Theory Companion Theory GE thick Map thick  2367a69dab37: P2 M Global Theory Companion Theory GE thick Map thick  2367a69dab37
-- statement:
--   The P2 M Global Theory Companion Theory GE thick Map thick  2367a69dab37 construction uses the P2 M Global Theory Companion Theory GE thick Map thick  2367a69dab37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealLeThickening.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealLeThickening.lean#L84-L86

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Definitions.hex_0c.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPowStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSupStatement
import Definitions.hex_7d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousFormStatement
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealLeThickening
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
variable {R : Type} [CommRing R] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_GE_thickMap_thick__2367a69dab37 (I : Ideal R) (e : ℕ) :
    thickMap R I e (PO R N) ≫ thickι R I N (e + 1) = thickι R I N e := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«thickMap_thickι» := P2M_GlobalTheory_CompanionTheory_GE_thickMap_thick__2367a69dab37
