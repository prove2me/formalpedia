-- Prove2me | Theorems.hex_5d.hex_dc.Thm_GlobalTheory_Proof_NormalFormAtPrime_nfLat_eq
-- name    : GlobalTheory.Proof.NormalFormAtPrime.nfLat_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:12.409161+00:00
-- url     : https://prove2.me/theorems/5ddc1f5c-b0c5-56e3-9c1f-c016d44f9719
-- title:
--   Normal Form At Prime: nf Lat eq
-- statement:
--   The Normal Form At Prime construction uses the nf Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L86-L94

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.Proof.NormalFormAtPrime.nfLat_eq {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (n c : ℕ) (e : Fin c → ℤ)
    (z : Sp E n) : IndefiniteRowSideFullHecke.SandwichNormalForm.nfLat P n c e z = (IndefiniteRowSideFullHecke.NormalFormInclusion.nfLat P (qOf P) n c e z : Set (Sp E (n + c))) := by sorry
