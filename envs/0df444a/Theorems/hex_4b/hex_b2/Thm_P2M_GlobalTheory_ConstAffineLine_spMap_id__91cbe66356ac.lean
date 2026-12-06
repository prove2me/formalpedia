-- Prove2me | Theorems.hex_4b.hex_b2.Thm_P2M_GlobalTheory_ConstAffineLine_spMap_id__91cbe66356ac
-- name    : P2M_GlobalTheory_ConstAffineLine_spMap_id__91cbe66356ac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:00.904069+00:00
-- url     : https://prove2.me/theorems/4bb20a10-e916-5d59-82a1-c6306e8182fb
-- title:
--   P2 M Global Theory Const Affine Line sp Map id  91cbe66356ac: P2 M Global Theory Const Affine Line sp Map id  91cbe66356ac
-- statement:
--   The P2 M Global Theory Const Affine Line sp Map id  91cbe66356ac construction uses the P2 M Global Theory Const Affine Line sp Map id  91cbe66356ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineLineMorphismConstantOfConstOnNonzero.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineLineMorphismConstantOfConstOnNonzero.lean#L15-L16

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_93.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineLineMorphismConstantOfConstOnNonzero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConstAffineLine

theorem P2M_GlobalTheory_ConstAffineLine_spMap_id__91cbe66356ac (R : Type) [CommRing R] : spMap (RingHom.id R) = 𝟙 (Sp R) := by sorry

alias «GlobalTheory».«ConstAffineLine».«spMap_id'» := P2M_GlobalTheory_ConstAffineLine_spMap_id__91cbe66356ac
