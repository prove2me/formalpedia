-- Prove2me | Theorems.hex_ce.hex_8d.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_cover_32f88253ec3d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_cover_32f88253ec3d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:41.180912+00:00
-- url     : https://prove2.me/theorems/ce8d8289-d35d-5b97-ae68-0b267587c509
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub cover 32f88253ec3d: P2 M Formalism Main Notions Bridge Lemma  c3sub cover 32f88253ec3d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub cover 32f88253ec3d construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub cover 32f88253ec3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L196-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L196-L220

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_cover_32f88253ec3d (L0 : LatticeW D) (hdet : ∀ M : LatticeW D, M ≤ L0 → ∃ de : ℕ, 1 ≤ de ∧ latticeDetW D M = de)
    (s : ℕ) (De : ℝ) (hfin : (indexBox De).Finite) :
    sublatticeQuadruples D L0 s De ⊆ ⋃ n ∈ hfin.toFinset, latticeQuadruples D L0 s n := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_cover» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_cover_32f88253ec3d
