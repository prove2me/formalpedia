-- Prove2me | Theorems.hex_76.hex_4b.Thm_GlobalTheory_GluedExp_glued_col
-- name    : GlobalTheory.GluedExp.glued_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:07:38.051367+00:00
-- url     : https://prove2.me/theorems/764b4f60-58f7-5595-88b8-8e993eb473e0
-- title:
--   Glued Exp: glued col
-- statement:
--   The Glued Exp construction uses the glued col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeFiniteExpansionsLocalField.lean#L130-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeFiniteExpansionsLocalField.lean#L130-L148

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactQLat
import Definitions.hex_93.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalField
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_db.hex_94.Thm_GlobalTheory_LastSteps_cosetInd_eq
import Theorems.hex_9c.hex_92.Thm_GlobalTheory_LastSteps_datum_eq
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_LastSteps_dual_ext
import Theorems.hex_cc.hex_39.Thm_GlobalTheory_LastSteps_exists_dual
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_LastSteps_exists_lifts
import Theorems.hex_c0.hex_ae.Thm_GlobalTheory_LastSteps_finsum_ofDual
import Theorems.hex_56.hex_a1.Thm_GlobalTheory_LastSteps_finsum_split
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_LastSteps_inDual_of_lifts
import Theorems.hex_5b.hex_d7.Thm_GlobalTheory_LastSteps_lastPair_hasVal
import Theorems.hex_ce.hex_0c.Thm_GlobalTheory_LastSteps_lifts_unique
import Theorems.hex_f8.hex_84.Thm_GlobalTheory_LastSteps_term_ne_zero
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_LastSteps_term_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData ValuativeRel IsLocalRing Matrix
open GlobalTheory.LastSteps (exists_dual dual_ext finsum_split finsum_ofDual exists_lifts lifts_unique cosetInd_eq
  inDual_of_lifts term_ne_zero term_zero datum_eq lastPair_hasVal)
noncomputable section
open GlobalTheory GlobalTheory.GluedExp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n n' : Type}
  [Fintype n] [Fintype n']
open Classical

theorem GlobalTheory.GluedExp.glued_col (q : Unif k) (χ : AddChar 𝓀[k] ℂ) (hχ : χ ≠ 1) (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k]
    (P : Pair k n') :
    latInd (gluedS q 1 P.ker P.vec) L = ((resCard k : ℂ) ^ Fintype.card n)⁻¹ •
      (tensCol (latInd P.ker L) (vecInd L) +
        ∑ Q ∈ withLat L, tensCol (latInd P.ker Q.ker + mainDatum q χ 1 P Q) (charInd χ Q)) := by sorry
