-- Prove2me | Theorems.hex_6a.hex_63.Thm_UpperTheory_N_bound_smallPrime_of_splitBound_cyclotomic
-- name    : UpperTheory.N.bound_smallPrime_of_splitBound_cyclotomic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:22:02.260801+00:00
-- url     : https://prove2.me/theorems/6a6307df-8a77-5562-b849-d48834a5da14
-- title:
--   N: bound small Prime of split Bound cyclotomic
-- statement:
--   The N construction uses the bound small Prime of split Bound cyclotomic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumRow.lean#L109-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumRow.lean#L109-L121

import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
variable {D : D7}

theorem UpperTheory.N.bound_smallPrime_of_splitBound_cyclotomic (L : SizeData₂ D) (P : ParameterChoice' D L) (ρ : FamilyRepresentationConstants.RhoFam D) (hK : KillingConditions.KillAt ρ)
    (hSha : TwistedPlaces.ShaFinOdd D) (i : D.nd.Loc) (hTw : TwistedPlaces.TwLoc D i) (hs : D.nd.l i ∈ D.host.small) (π : D.nd.X i)
    (hπ : π ∈ D.nd.Zgood i) (dc : TruncatedSeriesCountingIdentities.Decl D i) (h₁ h₂ h₃ : ℕ) (hh₁ : (h₁ : ℝ) ≤ 4 * RowSmall.hB L)
    (hh₂ : (h₂ : ℝ) ≤ 4 * RowSmall.hB L) (hh₃ : (h₃ : ℝ) ≤ 4 * RowSmall.hB L)
    (hW : ∀ u ∈ dc.col, (Br.h0W i u (ρ i) π : ℝ) ≤
      D.R.r * (c0L (D.nd.l i) D.host.condN h₂ (4 * D.R.n * D.R.nV) : ℝ))
    (hh : (h0 D.nd i dc.col : ℝ) ≤ (D.nd.s0 i : ℝ) + (Nat.log (D.nd.l i) D.R.t : ℝ))
    (hz : ∀ v ∈ D.nd.Q i, D.nd.zeta i v ≠ 1)
    (hconds : EmbeddingTypes.ShaBoundTheoremB i (ρ i) π dc (eL (D.nd.l i) D.host.condN h₁)
      (fun _ => c0L (D.nd.l i) D.host.condN h₂ (4 * D.R.n * D.R.nV))
      (cBL (D.nd.l i) D.host.condN h₃ (4 * D.R.n * D.R.nV) D.R.t)) :
    Bd ρ i π (costC L 6000 30000 (D.nd.l i)) := by sorry
