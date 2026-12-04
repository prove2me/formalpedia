-- Prove2me | Theorems.hex_b3.hex_56.Thm_GlobalTheory_Mem_Col2_HAt_Disc_quotT_equiv
-- name    : GlobalTheory.Mem.Col2.HAt.Disc.quotT_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:55:37.276482+00:00
-- url     : https://prove2.me/theorems/b356cf60-e908-5978-a58e-7e3cae21da8d
-- title:
--   Disc: quot T equiv
-- statement:
--   The Disc construction uses the quot T equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualModClassLatticeEquivQuotient.lean#L71-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualModClassLatticeEquivQuotient.lean#L71-L92

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_18.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualModClassLatticeEquivQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Disc

theorem GlobalTheory.Mem.Col2.HAt.Disc.quotT_equiv {X : Fields} {Pr : Primes X} (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) :
    Nonempty ((𝓞 X.E ⧸ Ideal.span {((Pr.T u : ℕ) : 𝓞 X.E)}) ≃ₗ[𝓞 X.E]
      ((∀ P : Pr.vT u, 𝓞 X.E ⧸ P.1.asIdeal) × (∀ P : Pr.vT u, 𝓞 X.E ⧸ (conjPrime₂ P.1).asIdeal))) := by sorry
