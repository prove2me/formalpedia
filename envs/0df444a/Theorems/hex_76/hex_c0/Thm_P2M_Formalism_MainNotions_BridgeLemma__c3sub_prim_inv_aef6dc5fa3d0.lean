-- Prove2me | Theorems.hex_76.hex_c0.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_prim_inv_aef6dc5fa3d0
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_prim_inv_aef6dc5fa3d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:31.04455+00:00
-- url     : https://prove2.me/theorems/76c0f001-eff2-4392-bf91-c6ed8ef28674
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub prim inv aef6dc5fa3d0: P2 M Formalism Main Notions Bridge Lemma  c3sub prim inv aef6dc5fa3d0
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub prim inv aef6dc5fa3d0 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub prim inv aef6dc5fa3d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L596-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L596-L613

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_prim_inv_aef6dc5fa3d0 (h : V →ₗ⋆[K] V →ₗ[K] K) (γ : V ≃ₗ[K] V) (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom h)
    (L : Submodule (𝓞 K) V) (j de : ℕ) :
    cntPrim h (Formalism.HermitianLatticesTheory.gmap γ L) j de = cntPrim h L j de := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_prim_inv» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_prim_inv_aef6dc5fa3d0
