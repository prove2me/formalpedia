-- Prove2me | Theorems.hex_8a.hex_36.Thm_GlobalTheory_EtC_DescLoc_pmap_comp
-- name    : GlobalTheory.EtC.DescLoc.pmap_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:23:36.792127+00:00
-- url     : https://prove2.me/theorems/8a369c4e-98e9-52b8-b5bc-2c77920d0a20
-- title:
--   Desc Loc: pmap comp
-- statement:
--   The Desc Loc construction uses the pmap comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafDescendAlongLocallyBijective.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafDescendAlongLocallyBijective.lean#L19-L21

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_b8.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafDescendAlongLocallyBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.DescLoc
variable {S : Type} [CommRing S] {P Q : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q)

theorem GlobalTheory.EtC.DescLoc.pmap_comp (P : Scheme.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U)
    (x : P.obj (op U)) : (P.map k.op).hom ((P.map g.op).hom x) = (P.map (k ≫ g).op).hom x := by sorry
