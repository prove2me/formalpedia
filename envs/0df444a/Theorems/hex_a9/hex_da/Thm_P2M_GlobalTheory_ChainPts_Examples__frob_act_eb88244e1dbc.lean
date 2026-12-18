-- Prove2me | Theorems.hex_a9.hex_da.Thm_P2M_GlobalTheory_ChainPts_Examples__frob_act_eb88244e1dbc
-- name    : P2M_GlobalTheory_ChainPts_Examples__frob_act_eb88244e1dbc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:18:18.274937+00:00
-- url     : https://prove2.me/theorems/a9dae2cd-3b89-59d7-9700-75565e9f89b4
-- title:
--   P2 M Global Theory Chain Pts Examples  frob act eb88244e1dbc: P2 M Global Theory Chain Pts Examples  frob act eb88244e1dbc
-- statement:
--   The P2 M Global Theory Chain Pts Examples  frob act eb88244e1dbc construction uses the P2 M Global Theory Chain Pts Examples  frob act eb88244e1dbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L138-L145

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
open GlobalTheory.ChainPts.Examples₂
open GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  (χ : Λ →+* ℤ)
variable {χ}
variable (p : ℕ) [Fact p.Prime]

theorem P2M_GlobalTheory_ChainPts_Examples__frob_act_eb88244e1dbc (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) {M : AM B Λ} (c : Λ) (g : Γ(B.X, ⊤))
    (hM : (M.ρ c : M.V ⟶ M.V) = smulHom M.V g) :
    ((frobA p h M).ρ c : (frobA p h M).V ⟶ (frobA p h M).V) = smulHom _ (g ^ p) := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«frob_act» := P2M_GlobalTheory_ChainPts_Examples__frob_act_eb88244e1dbc
