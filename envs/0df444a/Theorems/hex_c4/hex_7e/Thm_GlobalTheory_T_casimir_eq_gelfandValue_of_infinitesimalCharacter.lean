-- Prove2me | Theorems.hex_c4.hex_7e.Thm_GlobalTheory_T_casimir_eq_gelfandValue_of_infinitesimalCharacter
-- name    : GlobalTheory.T.casimir_eq_gelfandValue_of_infinitesimalCharacter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:25.574193+00:00
-- url     : https://prove2.me/theorems/c47e25d2-2a54-5292-8eab-855c6e42bf8e
-- title:
--   T: casimir eq gelfand Value of infinitesimal Character
-- statement:
--   The T construction uses the casimir eq gelfand Value of infinitesimal Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CasimirEqGelfandValueOfInfinitesimalCharacterStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CasimirEqGelfandValueOfInfinitesimalCharacterStatement.lean#L12-L13

import Mathlib
import Definitions.hex_62.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CasimirEqGelfandValueOfInfinitesimalCharacter
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_25.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CasimirEqGelfandValueOfInfinitesimalCharacterStatement
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.casimir_eq_gelfandValue_of_infinitesimalCharacter : ∀ (p q n : ℕ) (e : Ix p q ≃ Fin n) (ε : Fin n → Bool) (T : GrpData p q) (R : DSRep T) (σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)), BlockOrd e ε → Factors R.U e σ → ∀ χ : Fin n → ℂ, GlobalTheory.Dec.HasInfChar ε χ σ → ∀ v, casimir R.HK.act v = GlobalTheory.Dec.gelfVal χ 2 • v := by sorry
