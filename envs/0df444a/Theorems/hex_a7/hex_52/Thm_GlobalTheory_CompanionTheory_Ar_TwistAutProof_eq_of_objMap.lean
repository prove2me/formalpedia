-- Prove2me | Theorems.hex_a7.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_TwistAutProof_eq_of_objMap
-- name    : GlobalTheory.CompanionTheory.Ar.TwistAutProof.eq_of_objMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:11:51.41781+00:00
-- url     : https://prove2.me/theorems/a752fd4f-83fb-5e53-9e94-32b6de6514ba
-- title:
--   Twist Aut Proof: eq of obj Map
-- statement:
--   The Twist Aut Proof construction uses the eq of obj Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistAutHolds.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistAutHolds.lean#L17-L21

import Mathlib
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistInverseIsoStatement
import Definitions.hex_e1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistIsoNonemptyStatement
import Definitions.hex_cb.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapCompStatement
import Definitions.hex_b2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistObjMapFunctorialStatement
import Definitions.hex_06.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAllStatement
import Definitions.hex_55.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphismStatement
import Definitions.hex_7d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReducedStatement
import Definitions.hex_2b.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwistAutProof
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.TwistAutProof.eq_of_objMap {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    (Xo : Moduli D l) {S : Scheme.{0}} (s' : S ⟶ Sp (KA l)) (hS : IsReduced S) (o : Obj D l (baseKA l) s')
    (f₁ f₂ : S ⟶ Xo.X) (h₁ : f₁ ≫ Xo.s = s') (h₂ : f₂ ≫ Xo.s = s') (m₁ : ObjMap o Xo.univ f₁)
    (m₂ : ObjMap o Xo.univ f₂) : f₁ = f₂ := by sorry
