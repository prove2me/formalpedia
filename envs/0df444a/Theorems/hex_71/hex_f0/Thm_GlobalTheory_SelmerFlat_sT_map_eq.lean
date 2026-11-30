-- Prove2me | Theorems.hex_71.hex_f0.Thm_GlobalTheory_SelmerFlat_sT_map_eq
-- name    : GlobalTheory.SelmerFlat.sT_map_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:01:51.294327+00:00
-- url     : https://prove2.me/theorems/71f0a23a-9b3e-4928-90e5-99c4543d0012
-- title:
--   Selmer Flat: s T map eq
-- statement:
--   The Selmer Flat construction uses the s T map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L581-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L581-L612

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat

theorem GlobalTheory.SelmerFlat.sT_map_eq : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (Q : Finset (PlE D.host)) (O₁ O₂ : Type)
    [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁] [CommRing O₂] [IsDomain O₂]
    [IsDiscreteValuationRing O₂] (f : D.ntw.O0 i →+* O₁) (hf : Function.Injective f) (g : O₁ →+* O₂)
    (hg : Function.Injective g) [IsLocalHom g] (ψ : Formalism.MainNotions.N.GE D.nd →* O₁ˣ),
    sT D.loc D.ntwbr i s Q (g.comp f) (hg.comp hf) ((Units.map g.toMonoidHom).comp ψ) =
      sT D.loc D.ntwbr i s Q f hf ψ := by sorry
