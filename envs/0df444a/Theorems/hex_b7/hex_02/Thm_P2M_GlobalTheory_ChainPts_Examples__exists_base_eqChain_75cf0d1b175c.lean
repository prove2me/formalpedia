-- Prove2me | Theorems.hex_b7.hex_02.Thm_P2M_GlobalTheory_ChainPts_Examples__exists_base_eqChain_75cf0d1b175c
-- name    : P2M_GlobalTheory_ChainPts_Examples__exists_base_eqChain_75cf0d1b175c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:18:34.930368+00:00
-- url     : https://prove2.me/theorems/b702b667-d5ba-5c39-8b08-68dbc90fe853
-- title:
--   P2 M Global Theory Chain Pts Examples  exists base eq Chain 75cf0d1b175c: P2 M Global Theory Chain Pts Examples  exists base eq Chain 75cf0d1b175c
-- statement:
--   The P2 M Global Theory Chain Pts Examples  exists base eq Chain 75cf0d1b175c construction uses the P2 M Global Theory Chain Pts Examples  exists base eq Chain 75cf0d1b175c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L282-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L282-L289

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base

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

theorem P2M_GlobalTheory_ChainPts_Examples__exists_base_eqChain_75cf0d1b175c (p : ℕ) [Fact p.Prime] (o : ℕ) (Λ : Type) [CommRing Λ] (χ : Λ →+* ℤ) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : CharZero O)
      (_ : CharP (ResidueField O) p) (Q : EqChain p (Model.base O) Λ o),
      Q.lw.r = 1 ∧ Sc χ Q.lw.E' ∧ (∀ n, ¬ IsZero (Q.q n).mod.V) ∧ ∀ n, ¬ IsZero (Q.l n).mod.V := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«exists_base_eqChain» := P2M_GlobalTheory_ChainPts_Examples__exists_base_eqChain_75cf0d1b175c
