-- Prove2me | Theorems.hex_99.hex_d4.Thm_Makespan3_upper
-- name    : Makespan3.upper
-- status  : Open
-- author  : @axhoover
-- created : 2026-11-28T00:48:14.288086+00:00
-- url     : https://prove2.me/theorems/99d44cfd-e82a-4f56-bd74-b8d486887d89
-- title:
--   Upper bounds for the history and residual rules
-- statement:
--   Let $v$ be the root of $v^3-v^2-2v+1$ in $(0.445,0.446)$ and $L_*=\frac{2+17v-8v^2}{41}$. The history rule with $A=v^2$ and $0.194640\le L\le L_*$ has strict bound $1+v$. The residual rule with $A=\frac{1981}{10000}$, $L=\frac{973}{5000}$ has strict bound $\frac{26038}{18019}$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem upper : Makespan3.UpperBounds := by sorry

end Makespan3
