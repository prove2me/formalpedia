-- Prove2me | Theorems.hex_4d.hex_ac.Thm_Ning2026AFK_zeroSumFree_unit_smul
-- name    : Ning2026AFK.zeroSumFree_unit_smul
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:38.698308+00:00
-- url     : https://prove2.me/theorems/4dacc8fd-952a-5e9f-8a4b-9307cf452dfc
-- title:
--   Zero-sumfreeness is preserved under a global unit scalar in $(\mathbb{Z}/k\mathbb{Z})^r$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Scaling a zero-sumfree sequence.** Let $s$ be a zero-sumfree sequence in $(\mathbb{Z}/k\mathbb{Z})^r$ and let $u$ be a unit of $\mathbb{Z}/k\mathbb{Z}$. Multiplying every term by $u$ (coordinatewise) preserves zero-sumfreeness:
--
--   $$\mathrm{ZeroSumFree}\ s\ \Longrightarrow\ \mathrm{ZeroSumFree}\ (i\mapsto u\cdot s_i).$$
--
--   Indeed a sub-sum of the scaled sequence is $u$ times the corresponding sub-sum of $s$, and $u$ times a nonzero element of $(\mathbb{Z}/k\mathbb{Z})^r$ is nonzero because $u$ is a unit. This is the global companion of the coordinate-weighted variation `Ning2026AFK.weighted_units_zeroSumFree`: together they say the standard extremal zero-sumfree blocks can be rescaled termwise or coordinatewise at will when assembling larger constructions. A disproof would be an explicit zero-sum sub-sum after scaling, a finite certificate.
--
--   **Formalization Note.** `ZeroSumFree` is that of `Definitions.Def_Ning2026AFK_Defs`; the scaled sequence is written pointwise on coordinates.
--
--   **Why this is a variation.** Why this is a variation. Wave 6 proved concrete zero-sumfree sequences; this poses the rescaling principle for arbitrary zero-sumfree $s$, the global form of the weight flexibility the Davenport-constant constructions use.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on Ning2026AFK.units_zeroSumFree (Proved on Prove2Me, wave 6, Dec 2026; Ning 2026, arXiv:2612.06621), Definitions.Def_Ning2026AFK_Defs. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

/-- Transport of zero-sumfreeness under a global unit scalar in `(ZMod k)^r`. -/
theorem zeroSumFree_unit_smul (k r : ℕ) (u : (ZMod k)ˣ) {ι : Type*}
    {s : ι → (Fin r → ZMod k)} (hs : ZeroSumFree s) :
    ZeroSumFree (fun i j => (u : ZMod k) * s i j) := by sorry

end Ning2026AFK
