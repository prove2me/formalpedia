-- Prove2me | Theorems.hex_53.hex_a7.Thm_GlobalTheory_SymCob_secMap_surj
-- name    : GlobalTheory.SymCob.secMap_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:18:13.37675+00:00
-- url     : https://prove2.me/theorems/53a74042-6ea6-5ba3-b085-eef75a5ba060
-- title:
--   Sym Cob: sec Map surj
-- statement:
--   The Sym Cob construction uses the sec Map surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTwoCocycleFiniteCommGroupSchemeCobounda.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricTwoCocycleFiniteCommGroupSchemeCobounda.lean#L42-L51

import Mathlib
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
import Definitions.hex_a6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialCharacterFiniteCommGroup
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedGroupLikeStatement
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOfUnitMulComulEqTmulSelfStatement
import Definitions.hex_a7.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFiniteCommGroupSchemeCobounda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.CharKer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SymCob
open TensorProduct

theorem GlobalTheory.SymCob.secMap_surj (K : Type) [CommRing K] (B D : Type) [CommRing B] [CommRing D] [Algebra K B] [Algebra K D] :
    ∃ Ψ : Γ(((Spec (CommRingCat.of B)).asOver (Sp K) ⊗ (Spec (CommRingCat.of D)).asOver (Sp K)).left, ⊤) →+*
      B ⊗[K] D, ∀ x, GlobalTheory.CharExists.secMap K B D (Ψ x) = x := by sorry
