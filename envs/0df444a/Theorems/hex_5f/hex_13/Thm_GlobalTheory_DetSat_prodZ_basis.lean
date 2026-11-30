-- Prove2me | Theorems.hex_5f.hex_13.Thm_GlobalTheory_DetSat_prodZ_basis
-- name    : GlobalTheory.DetSat.prodZ_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:50:42.911888+00:00
-- url     : https://prove2.me/theorems/5f13ba58-e76b-5a8d-9d30-5a06f89aa8e4
-- title:
--   Det Sat: prod Z basis
-- statement:
--   The Det Sat construction uses the prod Z basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/MemNabStdOfDetMulIntegral.lean#L101-L108

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DetSat
variable {Ix : Type} [Fintype Ix] {n : ℕ}

theorem GlobalTheory.DetSat.prodZ_basis (k : Type) [Field k] (lam : Ix → DomWeight n) :
    LinearIndependent k (fun i => map (Int.castRingHom k) (prodZ lam i)) ∧
      Submodule.span k (Set.range fun i => map (Int.castRingHom k) (prodZ lam i)) =
        Formalism.GradedWeylDivisibility.tensorLat k k fun t =>
          Submodule.span k (Set.range fun m => map (Int.castRingHom k) (ssZ n (lam t).natW m)) := by sorry
