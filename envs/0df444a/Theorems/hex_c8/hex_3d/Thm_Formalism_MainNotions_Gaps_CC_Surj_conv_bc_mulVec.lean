-- Prove2me | Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_bc_mulVec
-- name    : Formalism.MainNotions.Gaps.CC.Surj.conv_bc_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:11:45.939287+00:00
-- url     : https://prove2.me/theorems/c83d448c-897b-5537-ab5d-d25a296e01a9
-- title:
--   Surj: conv bc mul Vec
-- statement:
--   The Surj construction uses the conv bc mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountConv.lean#L223-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountConv.lean#L223-L229

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_b5.hex_32.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountWaLat
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "Sv[" v "]" => tensInt (F := F) (adicCompletion F v) (intOE E)
  (ValuationSubring.toSubring (adicCompletionIntegers F v))
local notation "ιv[" v "]" => inclE (F := F) (E := E) (adicCompletion F v)

theorem Formalism.MainNotions.Gaps.CC.Surj.conv_bc_mulVec {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (γ : GL n A)
    (x : n → A) :
    ((bc φ γ : GL n B) : Matrix n n B) *ᵥ (fun i => φ (x i)) =
      fun i => φ (((γ : Matrix n n A) *ᵥ x) i) := by sorry
