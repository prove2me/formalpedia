-- Prove2me | Theorems.hex_5b.hex_71.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_locLe_zero__b1982a83f853
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_locLe_zero__b1982a83f853
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:44.896902+00:00
-- url     : https://prove2.me/theorems/5b7183a1-b953-5118-b171-25849e436da0
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec loc Le zero  b1982a83f853: P2 M Formalism L2 Global Theory Theory Fam Rec loc Le zero  b1982a83f853
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec loc Le zero  b1982a83f853 construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec loc Le zero  b1982a83f853 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L744-L750
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L744-L750

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_locLe_zero__b1982a83f853 {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    {w : HeightOneSpectrum (𝓞 K)} {A B : Submodule (𝓞 K) V} (h : DV.LocLe w 0 A B) :
    ∀ x ∈ A, ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ B := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«locLe_zero'» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_locLe_zero__b1982a83f853
