-- Prove2me | Theorems.hex_63.hex_78.Thm_P2M_GlobalTheory_Ord2_LocW_sm_mul__1570fe49fa0e
-- name    : P2M_GlobalTheory_Ord2_LocW_sm_mul__1570fe49fa0e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:37:03.993321+00:00
-- url     : https://prove2.me/theorems/6378a542-45bd-5c3f-a4a5-86a7071126cf
-- title:
--   P2 M Global Theory Ord2 Loc W sm mul  1570fe49fa0e: P2 M Global Theory Ord2 Loc W sm mul  1570fe49fa0e
-- statement:
--   The P2 M Global Theory Ord2 Loc W sm mul  1570fe49fa0e construction uses the P2 M Global Theory Ord2 Loc W sm mul  1570fe49fa0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L205-L206

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtensionStatement
import Definitions.hex_af.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlace
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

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
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.LocW
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_Ord2_LocW_sm_mul__1570fe49fa0e {L : ℝ} {k x : Qbar l} (hx : ‖x‖ ≤ L) (hk : ‖k‖ ≤ 1) : ‖x * k‖ ≤ L := by sorry

alias «GlobalTheory».«Ord2».«LocW».«sm_mul'» := P2M_GlobalTheory_Ord2_LocW_sm_mul__1570fe49fa0e
