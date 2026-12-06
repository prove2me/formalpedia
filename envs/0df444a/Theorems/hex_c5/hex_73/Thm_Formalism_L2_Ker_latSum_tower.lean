-- Prove2me | Theorems.hex_c5.hex_73.Thm_Formalism_L2_Ker_latSum_tower
-- name    : Formalism.L2.Ker.latSum_tower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:48:49.028388+00:00
-- url     : https://prove2.me/theorems/c57330cb-d5cc-5457-8a91-43f2e6fe1f6d
-- title:
--   Ker: lat Sum tower
-- statement:
--   The Ker construction uses the lat Sum tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/EntryG.lean#L37-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/EntryG.lean#L37-L96

import Definitions.hex_9b.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_EntryG
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_69.hex_49.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_EntryG
import Theorems.hex_f8.hex_0f.Thm_Formalism_L2_AtG_EntryG_isEntryG_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
open Formalism.L2.AlgTh (KerStd SplitS)
open Formalism.L2.AtG.EntryG (IsEntryG Term isEntryG_zero)
open Formalism.DivisionValues (vw)
variable {E : Type} [Field E] [NumberField E] {H M : Type} [AddCommGroup H] [Module (𝓞 E) H] [AddCommMonoid M]

theorem Formalism.L2.Ker.latSum_tower (A B C : Submodule (𝓞 E) H) (hCB : C ≤ B) (hBA : B ≤ A) (F : H → M)
    (hF : ∀ x c, c ∈ C → F (x + c) = F x) [Finite (↥A ⧸ C.comap A.subtype)] :
    latSum A C F = latSum A B fun x => latSum B C fun y => F (x + y) := by sorry
