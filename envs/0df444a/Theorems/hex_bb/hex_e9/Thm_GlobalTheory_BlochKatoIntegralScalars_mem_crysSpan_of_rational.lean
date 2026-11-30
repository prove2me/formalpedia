-- Prove2me | Theorems.hex_bb.hex_e9.Thm_GlobalTheory_BlochKatoIntegralScalars_mem_crysSpan_of_rational
-- name    : GlobalTheory.BlochKatoIntegralScalars.mem_crysSpan_of_rational
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:33:59.197834+00:00
-- url     : https://prove2.me/theorems/bbe92b78-e492-4571-b9f8-625170773c61
-- title:
--   Bloch Kato Integral Scalars: mem crys Span of rational
-- statement:
--   The Bloch Kato Integral Scalars construction uses the mem crys Span of rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean#L62-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean#L62-L112

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O₀ : Type} [CommRing O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  (Bw : LocBridge l E Ω Gw O₀) (P : LocPrime l) {m : ℕ}

theorem GlobalTheory.BlochKatoIntegralScalars.mem_crysSpan_of_rational {O' : Type} [CommRing O'] [IsDomain O'] (ι : O₀ →+* O')
    (hι : Function.Injective ι) (T : (Ω ≃ₐ[E] Ω) →* GL (Fin m) O₀)
    (c : ↥(Loc.GK Bw.Kw) → Fin m → ↥Bw.LL.1)
    (hc : c ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (P.PD Bw.Kw) (Bw.rep (T.comp Gw.subtype)))
    (y : ↥Gw → Fin m → FractionRing O')
    (hy : ∀ g a, ∃ n d : O₀, (d ≠ 0 ∧ Bw.toLL d * c (Bw.e g) a = Bw.toLL n) ∧
      algebraMap O' (FractionRing O') (ι d) * y g a = algebraMap O' (FractionRing O') (ι n))
    (z : ↥Gw → Fin m → KmodO O') (hz : ∀ g a, z g a = Submodule.Quotient.mk (y g a)) :
    z ∈ crysSpan Bw P ι T := by sorry
