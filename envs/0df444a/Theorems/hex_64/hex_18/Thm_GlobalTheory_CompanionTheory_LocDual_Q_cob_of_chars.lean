-- Prove2me | Theorems.hex_64.hex_18.Thm_GlobalTheory_CompanionTheory_LocDual_Q_cob_of_chars
-- name    : GlobalTheory.CompanionTheory.LocDual.Q.cob_of_chars
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:43.197427+00:00
-- url     : https://prove2.me/theorems/6418a209-5ed9-5c62-98d0-639210b4a515
-- title:
--   Q: cob of chars
-- statement:
--   The Q construction uses the cob of chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualQOfTopInj.lean#L271-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualQOfTopInj.lean#L271-L296

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q

theorem GlobalTheory.CompanionTheory.LocDual.Q.cob_of_chars {G : Type} [Group G] [TopologicalSpace G] {N : ℕ} {χ : G →* (ZMod N)ˣ}
    (hC : TopChars G N χ) {O : Type} [CommRing O] (I : Ideal O) [Finite (O ⧸ I)] (hN : (N : O) ∈ I) (u : G → O)
    (hu : ∀ g, ∃ k : ℕ, (k : ZMod N) = (χ g : ZMod N) ∧ (k : O) - u g ∈ I)
    (zb : G × G → O ⧸ I) (hlc : IsLocallyConstant zb)
    (hco : ∀ g h k, Ideal.Quotient.mk I (u g) * zb (h, k) - zb (g * h, k) + zb (g, h * k) - zb (g, h) = 0)
    (hch : ∀ ψ : (O ⧸ I) →+ ZMod N, ∃ f : G → ZMod N, IsLocallyConstant f ∧
      ∀ g h, (χ g : ZMod N) * f h - f (g * h) + f g = ψ (zb (g, h))) :
    ∃ f : G → O ⧸ I, IsLocallyConstant f ∧
      ∀ g h, Ideal.Quotient.mk I (u g) * f h - f (g * h) + f g = zb (g, h) := by sorry
