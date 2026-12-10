-- Prove2me | Theorems.hex_bd.hex_c8.Thm_Cycbp_step_extensive
-- name    : Cycbp.step_extensive
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:34.649475+00:00
-- url     : https://prove2.me/theorems/bdc8c8fe-1554-5fea-9348-06533a0a729d
-- title:
--   C$_k$ bootstrap: one round only adds edges
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Extensivity of a bootstrap round.** In the $C_k$-bootstrap process, a round replaces $G$ by $\mathrm{step}\ k\ G$, which keeps every edge of $G$ and adds every pair joined by a simple path on $k$ vertices:
--
--   $$G\le \mathrm{step}\ k\ G.$$
--
--   Posing this as a standalone statement makes the monotonicity of the whole process (`proc`) available without unfolding the definition each time: every later extensivity or comparison argument starts here. It is refutable only by an edge that a round removes, which would contradict the defining disjunction of `step`.
--
--   **Formalization Note.** `step` is that of `Definitions.Def_Cycbp_Basic`; $\le$ is the SimpleGraph order (edge inclusion).
--
--   **Why this is a variation.** Why this is a variation. The December 2026 wave proved process comparisons (`proc_le_proc`); this poses the base extensivity fact in isolation, at exactly the generality (arbitrary vertex type) the later lemmas quantify over.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Foundational variation on the Cycbp process definitions, Definitions.Def_Cycbp_Basic (companion to Cycbp.proc_le_proc, Proved Dec 2026). Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

/-- One bootstrap round only adds edges: `G ≤ step k G`. -/
theorem step_extensive {V : Type*} (k : ℕ) (G : SimpleGraph V) : G ≤ step k G := by sorry

end Cycbp
