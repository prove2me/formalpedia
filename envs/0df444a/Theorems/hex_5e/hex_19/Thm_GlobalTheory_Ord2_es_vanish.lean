-- Prove2me | Theorems.hex_5e.hex_19.Thm_GlobalTheory_Ord2_es_vanish
-- name    : GlobalTheory.Ord2.es_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T06:49:42.802087+00:00
-- url     : https://prove2.me/theorems/5e19eb2b-4217-5a15-b0e0-4d5c95dde850
-- title:
--   Ord2: es vanish
-- statement:
--   The Ord2 construction uses the es vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocPublishedOfLitCoh.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocPublishedOfLitCoh.lean#L16-L23

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BlochKatoCocycleUnramifiedAndGreenbergOrdinaryStatement
import Definitions.hex_c8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerVanishesOfDualVanishesStatement
import Definitions.hex_59.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StrictVanishingDualOfLiteratureStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrictStatement
import Definitions.hex_c3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocPublishedOfLitCoh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.es_vanish : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ES W A → BlochKatoSelmerVanishes l (Loc.colRep W) := by sorry
