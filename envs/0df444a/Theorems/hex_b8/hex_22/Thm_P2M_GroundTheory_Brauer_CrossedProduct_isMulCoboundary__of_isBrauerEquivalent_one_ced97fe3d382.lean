-- Prove2me | Theorems.hex_b8.hex_22.Thm_P2M_GroundTheory_Brauer_CrossedProduct_isMulCoboundary__of_isBrauerEquivalent_one_ced97fe3d382
-- name    : P2M_GroundTheory_Brauer_CrossedProduct_isMulCoboundary__of_isBrauerEquivalent_one_ced97fe3d382
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T07:55:05.162884+00:00
-- url     : https://prove2.me/theorems/b8220bf7-7980-4758-a242-8107b5a97877
-- title:
--   P2 M Ground Theory Brauer Crossed Product is Mul Coboundary  of is Brauer Equivalent one ced97fe3d382: P2 M Ground Theory Brauer Crossed Product is Mul Coboundary  of is Brauer Equivalent one ced97fe3
-- statement:
--   The P2 M Ground Theory Brauer Crossed Product is Mul Coboundary  of is Brauer Equivalent one ced97fe3d382 construction uses the P2 M Ground Theory Brauer Crossed Product is Mul Coboundary  of is Brauer Equivalent one ced97fe3d382 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/CrossedProductInj.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/CrossedProductInj.lean#L127-L132

import Mathlib
import Definitions.hex_e2.hex_ee.Def_GroundTheory_Brauer_CrossedProduct
import Definitions.hex_cb.hex_d7.Def_GroundTheory_Brauer_CrossedProductSimple
import Definitions.hex_af.hex_65.Def_GroundTheory_Brauer_CrossedProductMaps
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
import Definitions.hex_06.hex_6c.Def_GroundTheory_Brauer_CrossedProductInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open groupCohomology
universe u v
open GroundTheory.Brauer.CrossedProduct
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
variable {f : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ}

theorem P2M_GroundTheory_Brauer_CrossedProduct_isMulCoboundary__of_isBrauerEquivalent_one_ced97fe3d382 (hf : IsMulCocycle₂ f)
    (h : IsBrauerEquivalent (csaOf K (CrossedProduct hf)) (oneCSA K)) : IsMulCoboundary₂ f := by sorry

alias «GroundTheory».«Brauer».«CrossedProduct».«isMulCoboundary₂_of_isBrauerEquivalent_one» := P2M_GroundTheory_Brauer_CrossedProduct_isMulCoboundary__of_isBrauerEquivalent_one_ced97fe3d382
