-- Prove2me | Theorems.hex_6d.hex_42.Thm_GlobalTheory_Mem_UnramTower_unramIn_trans
-- name    : GlobalTheory.Mem.UnramTower.unramIn_trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:26:41.742539+00:00
-- url     : https://prove2.me/theorems/6d42b443-ef9f-5bc6-ac08-120e60ed8616
-- title:
--   Unram Tower: unram In trans
-- statement:
--   The Unram Tower construction uses the unram In trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramInTrans.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramInTrans.lean#L8-L36

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_ae.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Mem.Fld GlobalTheory.Published
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnramTower

theorem GlobalTheory.Mem.UnramTower.unramIn_trans : ∀ (K L N : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Field N] [NumberField N] [Algebra K L] [Algebra L N] [Algebra K N] [IsScalarTower K L N] [IsGalois K L] [IsGalois K N], (∀ 𝔭 : HeightOneSpectrum (𝓞 K), GlobalTheory.NT.UnramIn L 𝔭) → (∀ P : HeightOneSpectrum (𝓞 L), GlobalTheory.NT.UnramIn N P) → ∀ 𝔭 : HeightOneSpectrum (𝓞 K), GlobalTheory.NT.UnramIn N 𝔭 := by sorry
