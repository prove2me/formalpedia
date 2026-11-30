-- Prove2me | Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
-- name    : Formalism.UG.P.afsplitU_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:03:11.238368+00:00
-- url     : https://prove2.me/theorems/a228ba30-a2ef-4068-9e02-e31768bfc4ad
-- title:
--   P: afsplit U mem
-- statement:
--   The P construction uses the afsplit U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/AfsplitC.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/AfsplitC.lean#L122-L129

import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] {E : Type} [CommRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "R" => E ⊗[F] 𝔸

theorem Formalism.UG.P.afsplitU_mem (σ : E →ₐ[F] E) (J : Matrix n n E) (h : GL n Rv) (k : GL n R)
    (hh : h ∈ UPts σ J (v.adicCompletion F)) (hk : k ∈ UPts σ J 𝔸) :
    afsplitU v h k ∈ UPts σ J 𝔸 := by sorry
