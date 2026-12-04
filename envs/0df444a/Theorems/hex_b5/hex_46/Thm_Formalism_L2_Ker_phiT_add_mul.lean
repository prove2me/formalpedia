-- Prove2me | Theorems.hex_b5.hex_46.Thm_Formalism_L2_Ker_phiT_add_mul
-- name    : Formalism.L2.Ker.phiT_add_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:41:42.272508+00:00
-- url     : https://prove2.me/theorems/b546e3a3-93fc-5081-b4bf-0cfc300133b9
-- title:
--   Ker: phi T add mul
-- statement:
--   The Ker construction uses the phi T add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean#L97-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean#L97-L134

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Ker.phiT_add_mul (K : Type) [Field K] {a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
    (d : DecoSet E a ST SG) (d' : DecoSet E b ST SG') (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : ∀ P : ST, P.1 ∈ S)
    (T : ℕ) (hT : ∀ P : ST, (T : 𝓞 E) ∈ P.1.asIdeal) (x z : HomE E a b)
    (hz : z ∈ mulLat T (homAt S d.1.N d'.1.N)) :
    phiT K d.1 d'.1 (x + z) = phiT K d.1 d'.1 x := by sorry
