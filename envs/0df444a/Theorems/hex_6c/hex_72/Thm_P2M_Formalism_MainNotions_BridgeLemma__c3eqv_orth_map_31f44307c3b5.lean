-- Prove2me | Theorems.hex_6c.hex_72.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_orth_map_31f44307c3b5
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3eqv_orth_map_31f44307c3b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:30.330118+00:00
-- url     : https://prove2.me/theorems/6c72df06-db91-57fb-a468-a1c262aad555
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3eqv orth map 31f44307c3b5: P2 M Formalism Main Notions Bridge Lemma  c3eqv orth map 31f44307c3b5
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3eqv orth map 31f44307c3b5 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3eqv orth map 31f44307c3b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FibreCountOfPositions.lean#L66-L74

import Definitions.hex_27.hex_df.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PairsModuloNormFixedQuadruple
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__c3eqv_orth_map_31f44307c3b5 {n : S.V ≃ₗ[E] S.V} (h : n ∈ Formalism.HermitianLatticesTheory.isom S.hT) (U₁ U₂ : Submodule E S.V)
    (hU : ∀ v ∈ U₂, n.symm v ∈ U₁) {x : S.V} (hx : x ∈ orth S U₁) : n x ∈ orth S U₂ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3eqv_orth_map» := P2M_Formalism_MainNotions_BridgeLemma__c3eqv_orth_map_31f44307c3b5
