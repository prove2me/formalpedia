-- Prove2me | Theorems.hex_48.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_Comp_dl_mapQ
-- name    : Formalism.L2.GlobalTheoryTheory.Comp.dl_mapQ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:37:29.046251+00:00
-- url     : https://prove2.me/theorems/48e0db65-36e2-4326-ae5b-907ab559e5ed
-- title:
--   Comp: dl map Q
-- statement:
--   The Comp construction uses the dl map Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ExistsUnitaryOneDetEq.lean#L49-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ExistsUnitaryOneDetEq.lean#L49-L74

import Definitions.hex_0b.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_MemHatMapGlob
import Definitions.hex_0d.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_ExistsUnitaryOneDetEq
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem Formalism.L2.GlobalTheoryTheory.Comp.dl_mapQ (σ : E →ₐ[F] E) (J : Matrix n n E) (Q : Matrix m n E) (Q' : Matrix n m E) (h1 : Q * Q' = 1)
    (hQ : cT (σ : E →+* E) Q * (1 : Matrix m m E) * Q = J) (M : Submodule (𝓞 E) (n → E)) :
    dl σ (1 : Matrix m m E) (mapQ Q M) = mapQ Q (dl σ J M) := by sorry
